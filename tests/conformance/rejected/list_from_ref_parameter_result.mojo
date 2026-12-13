def pick(ref a: List[List[Int]], ref b: List[Int]) -> ref [a, b] List[Int]:
    return b


def f(mut xss: List[List[Int]], ref ys: List[Int]):
    xss[0] = List[Int](pick(xss, ys))


def main():
    var xss: List[List[Int]] = [[1], [2]]
    var ys: List[Int] = [5]
    f(xss, ys)
    print(xss)
