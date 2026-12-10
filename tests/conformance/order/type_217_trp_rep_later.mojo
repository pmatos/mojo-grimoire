@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int
    var ms: List[M]
    def __init__(out self, x: Int, var ms: List[M]):
        self.x = x
        self.ms = ms^

struct M:
    var x: Int
    def __init__(out self, y: Nope):
        pass

def main():
    print(1)
