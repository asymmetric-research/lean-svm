import json, sys, base64, urllib.request
feats = json.load(open(sys.argv[1]))
url = "https://api.mainnet-beta.solana.com"
out = {}
keys = [f["pubkey"] for f in feats]
for i in range(0, len(keys), 100):
    chunk = keys[i:i+100]
    req = {"jsonrpc": "2.0", "id": 1, "method": "getMultipleAccounts",
           "params": [chunk, {"encoding": "base64", "commitment": "finalized"}]}
    r = urllib.request.Request(url, data=json.dumps(req).encode(), headers={"Content-Type": "application/json", "User-Agent": "svm-model/0.1"})
    resp = json.load(urllib.request.urlopen(r, timeout=60))
    ctx_slot = resp["result"]["context"]["slot"]
    for k, acc in zip(chunk, resp["result"]["value"]):
        if acc is None:
            out[k] = None
        else:
            d = base64.b64decode(acc["data"][0])
            out[k] = int.from_bytes(d[1:9], "little") if len(d) >= 9 and d[0] == 1 else "pending"
print(json.dumps({"slot": ctx_slot, "features": out}, indent=1))
