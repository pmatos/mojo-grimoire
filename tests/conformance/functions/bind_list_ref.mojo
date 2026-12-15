def inc(x: Int) -> Int:
    return x + 1

def pick(ref a: List[def(x: Int) thin -> Int]) -> ref [a] List[def(x: Int) thin -> Int]:
    return a

def run(ref g: List[def(y: Int) thin -> Int]):
    print(g[0](3))

def main():
    var h: List[def(x: Int) thin -> Int] = [inc]
    run(pick(h))
    print(h[0](4))
