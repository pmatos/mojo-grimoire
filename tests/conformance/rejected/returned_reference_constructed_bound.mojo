def pick(ref a: List[List[Int]], ref b: List[Int]) -> ref [a, b] List[Int]:
    return b


def mk(ref x: List[Int]) -> List[Int]:
    return x.copy()


def f(mut xss: List[List[Int]], ref ys: List[Int]):
    ref r = pick(xss, ys)
    xss[0] = mk(r)


def main():
    var xss: List[List[Int]] = [[1], [2]]
    var ys: List[Int] = [5]
    f(xss, ys)
    print(xss)
