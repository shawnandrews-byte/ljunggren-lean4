"""ABLATION copy of loop.py: hints removed (--nohint) or kept, results isolated.
Original docstring: Qwen writes proofs, Lean judges, errors and Mathlib search results go back to Qwen.
usage: python loop.py [--rounds N] [--only name,...]
Statements are fixed by lemmas.json; Qwen supplies only the proof body.
Accepted proofs: proofs/<name>.lean. Full transcript: loop.log, transcript.jsonl"""
import argparse, atexit, json, pathlib, re, shlex, subprocess, sys, time, urllib.request
R = pathlib.Path(__file__).resolve().parent
P = R / "proofs"
A = R / "proofs_ablate"; A.mkdir(exist_ok=True)   # ablation writes here, never into proofs/
API = "http://127.0.0.1:5001"
ML = "/opt/mathlab/lean/.lake/packages/mathlib/Mathlib"
BAD = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|macro|macro_rules|syntax|elab|notation|run_cmd|set_option|instance|opaque)\b|#|debug\.")
OKAX = {"propext", "Classical.choice", "Quot.sound"}
SYS = ("You are an expert Lean 4 / Mathlib proof engineer. Output ONE ```lean block containing the theorem "
       "with exactly the given statement and a complete proof. No sorry. No other top-level declarations (use `have`). "
       "Unicode Lean 4 syntax, `fun x => ...`, Mathlib names. Keep it short. "
       "To look up Mathlib lemma names, add up to 3 lines after the block, each `SEARCH: regex` "
       "(matched against theorem names); results come back next round. No other prose.")

def log(*a):
    s = time.strftime("%H:%M:%S ") + " ".join(map(str, a))
    print(s, flush=True)
    with open(R / "loop_ablate.log", "a", encoding="utf-8") as f: f.write(s + "\n")

def wsl(script, stdin="", timeout=200):
    r = subprocess.run(["wsl.exe", "-d", "math", "--exec", "bash", "-c", script], input=stdin.encode(),
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
    return r.returncode, r.stdout.decode("utf-8", "replace")

def lean(src, tag):
    f = f"Scratch/loop_{tag}.lean"
    return wsl(f'export PATH="$HOME/.elan/bin:$PATH"; cd /opt/mathlab/lean && cat > {f} && timeout 170 lake env lean {f}', src)

def qwen(msgs, temp):
    body = json.dumps({"messages": msgs, "max_tokens": 2800, "temperature": temp,
                       "chat_template_kwargs": {"enable_thinking": False}}).encode()
    req = urllib.request.Request(API + "/v1/chat/completions", body, {"Content-Type": "application/json"})
    d = json.load(urllib.request.urlopen(req, timeout=480))
    c = d["choices"][0]
    return c["message"]["content"], c["finish_reason"], d["usage"]["completion_tokens"]

def search(rx):
    rx = rx.strip().strip("`").replace("'", ".")[:80]
    if not rx: return ""
    rx = re.sub(r"(?<![a-z])sum_", "(sum|prod)_", rx)  # most sum_ lemmas are generated from prod_
    pat = r"^(protected |private |@\[[^]]*\] *)*(theorem|lemma) [^ ]*(" + rx + ")"
    r = subprocess.run(["wsl.exe", "-d", "math", "--exec", "bash", "-s"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60,
        input=f"grep -rhE -A2 {shlex.quote(pat)} {ML} | head -24 | cut -c1-200\n".encode())
    o = r.stdout.decode("utf-8", "replace")
    return f"SEARCH {rx} (each prod_ lemma also exists as sum_):\n{o.strip() or '(no match)'}"

def context(L, name):
    s = (R / "base.lean").read_text(encoding="utf-8")
    pend = []
    for l in L:
        if l["name"] == name: break
        f = P / (l["name"] + ".lean")
        if f.exists(): s += "\n" + f.read_text(encoding="utf-8")
        else: s += "\n" + l["stmt"] + " := by\n  sorry\n"; pend.append(l["name"])
    return s + "\n", pend

def extract(txt, l):
    m = re.search(r"```(?:lean4?)?\s*\n(.*?)(?:```|\Z)", txt, re.S)
    code = (m.group(1) if m else txt).replace("\r", "")
    i = code.find(l["name"])
    if i < 0: return None, "block does not contain theorem " + l["name"]
    b = re.search(r":=[ \t]*(by\b)?", code[i:])
    if not b: return None, "no := by found"
    body = code[i + b.end():]
    if not b.group(1): return None, "proof must start with := by"
    body = body.rstrip()
    if BAD.search(body): return None, "forbidden token: " + BAD.search(body).group(0)
    if re.search(r"^\S", body.lstrip("\n") if body.startswith("\n") else "", re.M):
        return None, "proof body must be indented, with no other top-level declarations"
    return l["stmt"] + " := by" + body + "\n", None

def solve(l, L, rounds):
    name = l["name"]; ctx, pend = context(L, name); off = ctx.count("\n")
    avail = re.findall(r"^theorem .*?(?= := by)", ctx, re.M | re.S)
    task = ("Already proven, in scope (do not restate):\n" + "\n".join(avail) +
            "\n\nProve:\n```lean\n" + l["stmt"] + " := by\n```" + ("" if NOHINT else "\nHint: " + l["hint"]))
    prev = fb = ""; seen = set(); best = None   # best = (error count, code, feedback)
    sf = R / 'seeds_none' / (name + '.json')
    seed = json.load(open(sf, encoding='utf-8')) if sf.exists() else {'code': '', 'fb': ''}   # an earlier Qwen draft
    prev, fb = seed['code'], seed['fb']
    for r in range(1, rounds + 1):
        if r == 9: prev, fb, best = seed["code"], seed["fb"], None   # one fresh start
        elif best and r % 3 == 0: _, prev, fb = best   # return to the best attempt
        u = "/no_think\n" + task
        if prev: u += "\n\nYour last attempt:\n```lean\n" + prev + "```\nLean says:\n" + fb + "\nFix it. Change approach if the same error repeats."
        t0 = time.time()
        try: txt, fin, nt = qwen([{"role": "system", "content": SYS}, {"role": "user", "content": u}], 0.2 + 0.1 * (r % 5))
        except Exception as e:
            log(name, f"r{r} QWEN ERROR {e!r}"); 
            try: log("perf", urllib.request.urlopen(API + "/api/extra/perf", timeout=10).read()[:600])
            except Exception as e2: log("kobold unreachable", repr(e2)); sys.exit(3)
            continue
        tq = time.time() - t0
        code, why = extract(txt, l); t0 = time.time()
        if why: rc, out = 1, why
        else:
            rc, out = lean(ctx + code + f"\n#print axioms {name}\n", name)
            out = re.sub(r"Scratch/loop_\w+\.lean:(\d+)", lambda m: f"line {int(m.group(1)) - off}", out)
            out = "\n".join(x for x in out.splitlines() if "declaration uses `sorry`" not in x or "line -" not in x)
        ax = re.search(r"depends on axioms: \[(.*?)\]", out, re.S)
        axs = {a.strip() for a in ax.group(1).split(",")} if ax else set()
        ok = rc == 0 and "error" not in out and (axs <= OKAX or (pend and axs <= OKAX | {"sorryAx"})) and ("axioms" in out)
        log(name, f"r{r} {'PASS' if ok else 'fail'} qwen={tq:.0f}s/{nt}tok/{fin} lean={time.time()-t0:.0f}s",
            "" if ok else "| " + out.strip().replace("\n", " ")[:230])
        with open(R / "transcript_ablate.jsonl", "a", encoding="utf-8") as f:
            f.write(json.dumps({"lemma": name, "round": r, "reply": txt, "lean": out, "ok": ok}, ensure_ascii=False) + "\n")
        if ok:
            (A / (name + ".lean")).write_text(code, encoding="utf-8", newline="\n")
            if pend: log(name, "conditional on unproved:", pend)
            return True
        qs = re.findall(r"^SEARCH:\s*(.+)$", txt, re.M)[:3]
        qs += [x.split(".")[-1] for x in re.findall(r"[Uu]nknown (?:identifier|constant) [`'‘]([\w.']+)", out)][:2]
        res = "\n".join(search(q) for q in dict.fromkeys(qs))
        prev = code or prev
        fb = out.strip()[:2200] + ("\n(reply was cut off: be shorter)" if fin == "length" else "")
        if prev in seen: fb += "\nYou already tried exactly this. Use a different approach."
        seen.add(prev)
        if code and fin != "length":
            n = out.count("error")
            if best is None or n <= best[0]: best = (n, code, fb)
        if res: fb += "\n\nMathlib search results:\n" + res[:2500]
    return False

ap = argparse.ArgumentParser(); ap.add_argument("--rounds", type=int, default=12); ap.add_argument("--only", default="")
ap.add_argument("--selftest", action="store_true"); ap.add_argument("--nohint", action="store_true")
a = ap.parse_args(); NOHINT = a.nohint; sys.stdout.reconfigure(encoding="utf-8")
# WSL shuts down when idle and takes ~25 s to boot: hold it open for this run
keep = subprocess.Popen(["wsl.exe", "-d", "math", "--exec", "sleep", "21600"], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
atexit.register(keep.terminate)
L = json.load(open(R / "lemmas.json", encoding="utf-8"))
if a.selftest:
    g = {"name": "t1", "stmt": "theorem t1 (a b : ℕ) : a + b = b + a"}
    for body, want in (("\n  omega", True), ("\n  rfl", False)):
        c, w = extract("```lean\n" + g["stmt"] + " := by" + body + "\n```", g); assert not w, w
        t = time.time(); rc, o = lean("import Mathlib\n" + c + "#print axioms t1\n", "self")
        print((rc == 0) == want, f"{time.time()-t:.1f}s", o[:150])
    print("guards", [extract("```lean\n" + g["stmt"] + " := by" + b + "\n```", g)[1] for b in ("\n  sorry", "\n  omega\naxiom x : False", "\n  omega\ntheorem t2 : True := trivial")])
    print(search("sum_Ico_reflect")); sys.exit()
todo = [l for l in L if (not a.only or l["name"] in a.only.split(",")) and not (A / (l["name"] + ".lean")).exists()]
for l in todo:
    log("START", l["name"]); log("END", l["name"], "PASS" if solve(l, L, a.rounds) else "UNSOLVED")
log("DONE ablate(nohint=%s) proved:" % NOHINT, [l["name"] for l in L if (A / (l["name"] + ".lean")).exists()])
