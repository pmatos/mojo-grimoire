@fieldwise_init
struct S:
    var x: Int
    var y: Bool
    def __init__(out self, x: Int, var y: Bool):
        self.x = 7
        self.y = y

def main():
    var s = S(4, True)
    print(s.x)
