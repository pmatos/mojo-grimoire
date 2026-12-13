def pick(ref a: List[List[Int]], ref b: List[Int]) -> ref [a, b] List[Int]:
    return b


def mk(mut x: List[Int]) -> List[Int]:
    return x.copy()


def f(mut xss: List[List[Int]], ref ys: List[Int]):
    xss[0] = mk(pick(xss, ys))


def main():
    var xss: List[List[Int]] = [[1], [2]]
    var ys: List[Int] = [5]
    f(xss, ys)
    print(xss)
