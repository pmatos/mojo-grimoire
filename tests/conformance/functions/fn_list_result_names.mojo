def inc(x: Int) -> Int:
    return x + 1

def fs() -> List[def(x: Int) thin -> Int]:
    return [inc]

def main():
    var h: def() thin -> List[def(y: Int) thin -> Int] = fs
    var g = h()
    print(g[0](1))
