@fieldwise_init
struct R(TrivialRegisterPassable):
    var xs: List[Int]

struct S:
    var x: Int
    def __init__(out self, y: Nope):
        pass

def main():
    print(1)
