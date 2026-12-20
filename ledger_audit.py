import json, collections
rows=[json.loads(x) for x in open("transcript.jsonl",encoding="utf-8")]
by=collections.OrderedDict()
for r in rows: by.setdefault(r["lemma"],[]).append(r)
for n in ("p4_algebra","ljunggren_p4_mul","choose_mul_W_eq","factorial_mul_eq",
          "prod_expand_quad","prod_mp_sub6","bern_step"):
    a=by.get(n,[])
    print("%-20s records=%-3d ok_at=%s"%(n,len(a),next((i+1 for i,x in enumerate(a) if x["ok"]),None)))
print("total records",len(rows),"distinct lemmas",len(by))
all6={l["name"] for l in json.load(open("lemmas_all6.json",encoding="utf-8"))}
print("transcript names not in final cohort:",sorted(set(by)-all6))
print("cohort names with zero records:",sorted(all6-set(by)))
