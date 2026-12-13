def inc(x: Int) -> Int:
    return x + 1


def add(a: Int, b: Int) -> Int:
    return a + b


def main():
    var g = inc
    g = add
    print(g(1))
