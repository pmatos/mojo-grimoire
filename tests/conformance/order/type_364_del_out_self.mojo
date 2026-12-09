struct A(Movable):
    var x: Int

    def __del__(out self):
        pass

def main():
    print(1)
