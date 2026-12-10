@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int
    var ms: List[M]

@fieldwise_init
struct M(TrivialRegisterPassable):
    var ys: List[Int]

def main():
    print(1)
