def pick(var x: List[Int], var y: List[Int]) -> ref [x, y] List[Int]:
    return x


def main():
    var x: List[Int] = [5]
    ref r = pick(x^, [1])
    x = [2, 3]
    print(len(r))
