@fieldwise_init
struct A(Movable):
    var b: B
def h():
    var b: Bool = 6
    print(b)

@fieldwise_init
struct B(TrivialRegisterPassable):
    var x: Int
    var x: Int
def main():
    print(1)
