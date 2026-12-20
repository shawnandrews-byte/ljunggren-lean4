"""Fill the paper's measured numbers from the real artifacts. No hand-edited numbers."""
import json, pathlib, re, glob
R = pathlib.Path(__file__).resolve().parent
L = json.load(open(R/"lemmas_all6.json", encoding="utf-8"))
lean = (R/"LjunggrenBern.lean").read_text(encoding="utf-8")
rows = [json.loads(x) for x in open(R/"transcript.jsonl", encoding="utf-8")]
by = {}
for r in rows: by.setdefault(r["lemma"], []).append(r)
def attempts_ok(n):
    a = by.get(n, [])
    return next((i+1 for i, x in enumerate(a) if x["ok"]), None)
def attempts(n):
    a = by.get(n, [])
    return next((i+1 for i, x in enumerate(a) if x["ok"]), len(a))
# model generation seconds, from every loop log line
secs = 0
dev = [f for f in list(R.glob("loop*.log")) + list(R.glob("a*.out")) + list(R.glob("b*.out")) if not f.name.startswith("abl")]
abl_secs = 0
for f in R.glob("abl*.out"):
    for m in re.finditer(r"qwen=(\d+)s", f.read_text(encoding="utf-8", errors="replace")): abl_secs += int(m.group(1))
for f in dev:
    for m in re.finditer(r"qwen=(\d+)s", f.read_text(encoding="utf-8", errors="replace")): secs += int(m.group(1))
# ablation
# ablation: aggregated by ablation_stats.py across repeated runs
import subprocess, sys
subprocess.run([sys.executable, str(R/"ablation_stats.py")], check=True, capture_output=True)
summ = json.load(open(R/"ablation_summary.json", encoding="utf-8"))
def fmt(c):
    d = summ.get(c)
    if not d: return "n/a"
    return (f"a mean of {d['mean']:g} of {d['total']}"
            + (f" (individual repetitions: {', '.join(map(str, d['per_rep']))})" if d['reps'] > 1 else " (single repetition)"))
tab = ["\\begin{tabular}{lrr}", "\\toprule", "lemma & attempts & hint words \\\\", "\\midrule"]
for l in L:
    tab.append(f"\\texttt{{{l['name'].replace('_', chr(92)+'_')}}} & {attempts(l['name'])} & {len(l['hint'].split())} \\\\")
tab += ["\\bottomrule", "\\end{tabular}"]
(R/"paper"/"lemmas_table.tex").write_text("\n".join(tab), encoding="utf-8")
vals = {
 "NLEM": str(len(L)),
 "NTHM": str(len(re.findall(r"^theorem ", lean, re.M))),
 "NATT": str(len(rows)),
 "NLINES": str(len(lean.splitlines())),
 "NDRIVER": str(len((R/"loop.py").read_text(encoding='utf-8').splitlines())),
 "NQWEN": str(sum(1 for l in L if "author" not in l)),
 "ABLHINT": fmt("hint"),
 "ABLNONE": fmt("nohint"),
 "ABLREPS": str(summ.get("hint", {}).get("reps", 0)),
 "ABLHINTUNION": str(summ.get("hint", {}).get("union", 0)),
 "ABLHINTALL": str(summ.get("hint", {}).get("always", 0)),
 "ABLNONEUNION": str(summ.get("nohint", {}).get("union", 0)),
 "ABLNONEALL": str(summ.get("nohint", {}).get("always", 0)),
 "NLEMABL": str(len(json.load(open(R/"lemmas.json", encoding="utf-8")))),
 "NBASE": str(len(re.findall(r"^theorem ", (R/"base.lean").read_text(encoding="utf-8"), re.M))),
 "NAUX": str(len(re.findall(r"^theorem ", lean, re.M))
             - len(re.findall(r"^theorem ", (R/"base.lean").read_text(encoding="utf-8"), re.M))
             - len(L)),
 "WALL": f"{secs/3600:.1f} hours",
 "WALLABL": f"{abl_secs/3600:.1f} hours",
 "ABLHINTMATCHED": str(sum(1 for l in L if (lambda k: k and k <= 4)(attempts_ok(l["name"])))),
 "MEDATT": str(int(__import__("statistics").median([attempts_ok(l["name"]) for l in L if attempts_ok(l["name"])]))),
}
p = R/"paper"/"main.tex"; s = p.read_text(encoding="utf-8")
for k, v in vals.items():
    s2 = re.sub(r"(\\newcommand\{\\" + k + r"\}\{)[^}]*(\})", lambda m: m.group(1)+v+m.group(2), s)
    if s2 == s and "\\newcommand{\\"+k+"}" in s: print("WARN not substituted:", k)
    s = s2
p.write_text(s, encoding="utf-8", newline="\n")
print(json.dumps(vals, indent=1))
print("ablation summary:", json.dumps(summ))
