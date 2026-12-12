def inc(x: Int) -> Int:
    return x + 1


def main():
    print((inc)(1))
    var g = inc
    print((g)(2))
