struct S(Copyable):
    var x: Int

    def __init__(out self, x: Int):
        self.x = x

    def __init__(out self, o: String):
        self.x = 2

def main():
    print(S("a").x)
