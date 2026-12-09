@fieldwise_init
struct H(Movable):
    var n: Int


def one() -> Int:
    return 1


def main():
    var t = True
    var x = 1
    var y: List[Int] = [1]
    var ys: List[List[Int]] = [[1]]
    var al: Array[List[Int], 2] = [[1], [2]]
    var h = H(1)
    print([y.copy(), y] == x)
