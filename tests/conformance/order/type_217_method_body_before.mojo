struct S:
    var x: Int
    def __init__(out self):
        self.x = 1
    def g(self):
        print(nope)

@fieldwise_init
struct R(TrivialRegisterPassable):
    var xs: List[Int]

def main():
    print(1)
