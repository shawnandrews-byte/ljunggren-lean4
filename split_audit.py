import json, collections
rows=[json.loads(x) for x in open("transcript.jsonl",encoding="utf-8")]
by=collections.OrderedDict()
for r in rows: by.setdefault(r["lemma"],[]).append(r)
a=by["ljunggren_p4_mul"]
first=next((i+1 for i,r in enumerate(a) if "p4_algebra" in (r["reply"] or "")),None)
print("ljunggren_p4_mul: attempts=%d, first attempt whose REPLY cites p4_algebra = %s"%(len(a),first))
print("ok at:",next(i+1 for i,r in enumerate(a) if r["ok"]))
c=by["choose_mul_W_eq"]
print("choose_mul_W_eq attempts=%d, att1 rejection=%r"%(len(c),(c[0]["lean"] or "")[:40]))
# how many cohort lemmas had >0 failed attempts at all
L=[l["name"] for l in json.load(open("lemmas_all6.json",encoding="utf-8"))]
multi=[(n,len(by[n])) for n in L if n in by and len(by[n])>1]
print("lemmas needing >1 attempt:",len(multi))
