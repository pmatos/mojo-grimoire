def bump(mut w: List[Int]) -> Array[Array[Int, 1], 1]:
    w[0] = 5
    return [[0]]


def main():
    var w: List[Int] = [1]
    print(List[Array[Array[Int, 1], 1]]([[[w[0]]], bump(w)]))
