@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int
    def __deinit__(deinit self):
        pass

struct S:
    var x: Int
    def __init__(out self, y: Nope):
        pass

def main():
    print(1)
