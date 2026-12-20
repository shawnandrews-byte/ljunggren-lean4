import json,pathlib
L=json.load(open("lemmas_all5.json",encoding="utf-8")); P=pathlib.Path("proofs")
miss=[l["name"] for l in L if not (P/(l["name"]+".lean")).exists()]
s=pathlib.Path("base.lean").read_text(encoding="utf-8")
for l in L:
    if l["name"] not in miss:
        t=(P/(l["name"]+".lean")).read_text(encoding="utf-8"); assert t.startswith(l["stmt"]+" := by"),l["name"]; s+="\n"+t
    else: s+="\n"+l["stmt"]+" := by\n  sorry\n"
s+="\n"+"".join(f"#print axioms {l['name']}\n" for l in L)
pathlib.Path("LjunggrenShape.lean").write_text(s,encoding="utf-8",newline="\n"); print("missing:",miss)
