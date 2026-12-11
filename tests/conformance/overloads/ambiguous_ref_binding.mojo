def f(ref x: Int, k: List[Int]) -> ref [x] Int:
    return x


def f(ref x: Int, k: Array[Int, 2]) -> ref [x] Int:
    return x


def main():
    var a = 1
    ref r = f(a, [1, 2])
    print(r)
