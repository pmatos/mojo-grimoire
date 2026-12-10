@fieldwise_init
struct R(TrivialRegisterPassable):
    var a: Array[S, 2]

@fieldwise_init
struct S(Movable):
    var b: Array[R, 2]

def main():
    print(1)
