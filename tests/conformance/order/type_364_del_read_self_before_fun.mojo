struct A(Movable):
    var x: Int

    def __del__(self):
        pass

def later():
    var b: Bool = 5
    print(b)

def main():
    print(1)
