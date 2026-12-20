import json, re, pathlib
R=pathlib.Path("."); BAD=re.compile(r"\bsorry\b|\badmit\b|\bnative_decide\b")
def extract(txt,l):
    m=re.search(r"```(?:lean4?)?\s*\n(.*?)(?:```|\Z)",txt,re.S)
    code=(m.group(1) if m else txt).replace("\r","")
    i=code.find(l["name"])
    if i<0: return None
    b=re.search(r":=[ \t]*(by\b)?",code[i:])
    if not b or not b.group(1): return None
    body=code[i+b.end():].rstrip()
    if BAD.search(body): return None
    return l["stmt"]+" := by"+body+"\n"
L={l["name"]:l for l in json.load(open("lemmas_all6.json",encoding="utf-8"))}
rows=[json.loads(x) for x in open("transcript.jsonl",encoding="utf-8")]
norm=lambda s: re.sub(r"\s+"," ",s or "").strip()
gen={}
for r in rows:
    l=L.get(r["lemma"])
    if not l or not r.get("ok"): continue
    c=extract(r["reply"],l)
    if c: gen.setdefault(norm(c),[]).append((r["lemma"],r["round"]))
mm=[];um=[]
for n,l in L.items():
    f=R/"proofs"/(n+".lean")
    if not f.exists(): um.append((n,"NO FILE",l.get("author","qwen"))); continue
    (mm if norm(f.read_text(encoding="utf-8")) in gen else um).append(
        n if norm(f.read_text(encoding="utf-8")) in gen else (n,"no match",l.get("author","") or "qwen"))
print("match a logged successful generation: %d of %d"%(len(mm),len(L)))
print("NOT matching:")
for x in um: print("  %-24s %-10s author=%s"%x)
