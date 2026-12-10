@fieldwise_init
struct H(Movable):
    var rs: List[R]

def f():
    print(nope)

@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int
    def __deinit__(deinit self):
        pass

def main():
    print(1)
