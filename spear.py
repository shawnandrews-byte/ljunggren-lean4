import json, collections
from scipy.stats import spearmanr
rows=[json.loads(x) for x in open("transcript.jsonl",encoding="utf-8")]
by=collections.Counter(r["lemma"] for r in rows)
L=json.load(open("lemmas_all6.json",encoding="utf-8"))
p3={l["name"] for l in json.load(open("lemmas.json",encoding="utf-8"))}
def rows_for(S):
    w=[len((l.get("hint") or "").split()) for l in S]
    a=[by.get(l["name"],0) for l in S]
    return w,a
w,a=rows_for(L); print("all 56: rho=%.2f p=%.2f"%spearmanr(w,a))
S=[l for l in L if l["name"] in p3]; w,a=rows_for(S); print("p3 29:  rho=%.2f p=%.2f"%spearmanr(w,a))
S=[l for l in L if l["name"] not in p3]; w,a=rows_for(S); print("p4 27:  rho=%.2f p=%.2f"%spearmanr(w,a))
