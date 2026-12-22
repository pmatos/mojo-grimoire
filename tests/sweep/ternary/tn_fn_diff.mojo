def a(x: Int) -> Int:
    return x + 1


def b(x: Int) -> Bool:
    return x > 2


def main():
    var c = False
    var g = a if c else b
    print(g(1))
