import json,pathlib
R=pathlib.Path(".")
tot=sum(len((R/"proofs"/(l["name"]+".lean")).read_text(encoding="utf-8")) for l in json.load(open("lemmas_all6.json",encoding="utf-8")))
base=len((R/"base.lean").read_text(encoding="utf-8"))
print("full concatenated context chars:",tot+base,"~tokens(/3.2):",int((tot+base)/3.2))
