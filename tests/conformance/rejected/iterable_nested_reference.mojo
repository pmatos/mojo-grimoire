def same(ref x: Int) -> ref [x] Int:
    return x


def bump(mut w: List[Int]) -> Array[Int, 1]:
    w[0] = 5
    return [0]


def main():
    var w: List[Int] = [1]
    print(List[Array[Int, 1]]([[same(w[0])], bump(w)]))
