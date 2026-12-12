def inc(x: Int) -> Int:
    return x + 1

def apply(g: Int) -> Int:
    return g

def apply(g: List[Int]) -> Int:
    return g[0]

def main():
    var h = inc
    print(apply([h(1)]))
