def g(x: Int) -> Int:
    return 1


def g(var x: Int) -> Int:
    return 2


def h(mut x: Int) -> Int:
    return 3


def h(var x: Int) -> Int:
    return 4


def main():
    var a = 5
    print(g(3), g(a), h(a), h(3))
