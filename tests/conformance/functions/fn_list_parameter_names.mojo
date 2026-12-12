def inc(x: Int) -> Int:
    return x + 1

def apply(fs: List[def(x: Int) thin -> Int]) -> Int:
    return fs[0](1)

def main():
    var h: def(List[def(y: Int) thin -> Int]) thin -> Int = apply
    var fs: List[def(y: Int) thin -> Int] = [inc]
    print(h(fs))
