def pick(ref a: List[List[Int]], ref b: List[Int]) -> ref [a, b] List[Int]:
    return b


def pair(ref x: List[Int], yss: List[List[Int]]):
    print(x, yss)


def f(mut xss: List[List[Int]], ref ys: List[Int]):
    ref r = pick(xss, ys)
    pair(r, xss)


def main():
    var xss: List[List[Int]] = [[1], [2]]
    var ys: List[Int] = [5]
    f(xss, ys)
    print(xss)
