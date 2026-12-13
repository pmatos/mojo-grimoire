def inc(x: Int) -> Int:
    return x + 1


def main():
    var g = inc
    var h: def(y: Int) thin -> Int = g
    print(h(1))
