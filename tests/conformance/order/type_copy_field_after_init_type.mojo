@fieldwise_init
struct S(Copyable):
    var copy: Int
    def __init__(out self, y: Nope):
        self.copy = y

def main():
    print(1)
