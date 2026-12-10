def f(r: R, x: Int) -> ref [x] Int:
    return x

@fieldwise_init
struct R(TrivialRegisterPassable):
    var xs: List[Int]

def main():
    print(1)
