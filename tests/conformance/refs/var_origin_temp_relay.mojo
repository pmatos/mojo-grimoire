def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def relay(ref x: List[Int]) -> ref [x] List[Int]:
    return f([1])


def main():
    var xs: List[Int] = [1]
    ref r = relay(xs)
    print(7)
