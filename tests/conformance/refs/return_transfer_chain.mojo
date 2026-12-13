def f(mut a: List[Int]) -> ref [a] List[Int]:
    print(len(a))
    return a^


def g(mut a: List[Int]) -> ref [a] List[Int]:
    ref r = f(a)
    r.append(2)
    return r


def main():
    var x: List[Int] = [1]
    ref y = g(x)
    print(len(y))
    print(len(x))
