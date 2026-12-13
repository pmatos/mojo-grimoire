def bump(mut w: List[Int]) -> Array[Int, 1]:
    w[0] = 5
    return [0]


def main():
    var w: List[Int] = [1]
    var v: List[Int] = [2]
    print(List[Array[Int, 1]]([[w[0]], bump(v)]))
