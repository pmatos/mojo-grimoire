@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int
    def __init__(out self, x: Int):
        self.x = x

def main():
    print(1)
