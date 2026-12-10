@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int
    var ys: List[Int]
    def __init__(out self, x: Int, var ys: List[Int]):
        self.x = x
        self.ys = ys^

def main():
    print(1)
