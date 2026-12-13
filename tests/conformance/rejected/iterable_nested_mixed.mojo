def bump(mut w: List[Int]) -> Array[Bool, 1]:
    w[0] = 5
    return [False]


def main():
    var w: List[Int] = [1]
    print(List[Array[Int, 1]]([[w[0]], bump(w)]))
