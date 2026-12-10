@fieldwise_init
struct R(TrivialRegisterPassable):
    var ms: List[M]

struct M:
    var x: Int
    def __init__(out self, y: Nope):
        pass

def main():
    print(1)
