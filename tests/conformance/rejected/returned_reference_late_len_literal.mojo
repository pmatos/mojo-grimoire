def sel(ref a: Int, ref b: Int) -> ref [a, b] Int:
    return b


def grow(mut xs: List[Int]) -> Int:
    xs.append(9)
    return 1


def main():
    var xs: List[Int] = [4]
    var y = 5
    var a = len([sel(xs[0], y), grow(xs)])
    print(a, xs)
