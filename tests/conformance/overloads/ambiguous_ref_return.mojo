def f(ref x: Int, k: List[Int]) -> ref [x] Int:
    return x


def f(ref x: Int, k: Array[Int, 2]) -> ref [x] Int:
    return x


def h(ref y: Int) -> ref [y] Int:
    return f(y, [1, 2])


def main():
    var a = 1
    print(h(a))
