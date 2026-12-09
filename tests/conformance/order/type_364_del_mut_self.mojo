struct A(Movable):
    var x: Int

    def __del__(mut self):
        pass

def main():
    print(1)
