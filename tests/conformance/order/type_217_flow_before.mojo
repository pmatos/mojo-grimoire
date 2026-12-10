def f():
    var x: Int
    print(x)

@fieldwise_init
struct R(TrivialRegisterPassable):
    var xs: List[Int]

def main():
    print(1)
