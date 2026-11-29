def sameL(ref x: List[Int]) -> ref [x] List[Int]:
    return x


def main():
    var xs: List[Int] = [1]
    var ys: List[Int] = [2]
    var rl: List[List[Int]] = [[1]]
    print(len(sameL(xs) + sameL(ys)))
