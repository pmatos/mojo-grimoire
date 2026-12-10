struct S:
    var x: Int
    def __init__(out self, y: Nope):
        pass

@fieldwise_init
struct R(TrivialRegisterPassable):
    var xs: List[Int]

def main():
    print(1)
