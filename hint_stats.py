import json, statistics as st
R="."
all6=json.load(open(f"{R}/lemmas_all6.json",encoding="utf-8"))
p3=[l["name"] for l in json.load(open(f"{R}/lemmas.json",encoding="utf-8"))]
def wc(l): return len((l.get("hint") or "").split())
A=[l for l in all6 if l["name"] in p3]; B=[l for l in all6 if l["name"] not in p3]
for nm,S in (("p3",A),("p4",B)):
    w=[wc(l) for l in S]
    print(nm,"n=%d"%len(S),"mean=%.0f"%st.mean(w),"median=%d"%st.median(w),"max=%d"%max(w))
sup=[l["name"] for l in all6 if "claude" in (l.get("author") or "")]
print("supervisor-written bodies:",sup)
print("all in p4 part:", all(n not in p3 for n in sup))
print("longest hint:", max(all6,key=wc)["name"], max(wc(l) for l in all6))
