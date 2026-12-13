def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def relay(ref x: List[Int]) -> ref [x] List[Int]:
    ref r = f([1])
    return r


def main():
    var xs: List[Int] = [1]
    ref r = relay(xs)
    print(7)
