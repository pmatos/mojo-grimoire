@fieldwise_init
struct S(Copyable):
    var xs: List[Int]
    var r: Res

@fieldwise_init
struct Res(Movable):
    var x: Int

@fieldwise_init
struct R(TrivialRegisterPassable):
    var xs: List[Int]

def main():
    print(1)
