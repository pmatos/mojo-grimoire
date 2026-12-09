struct A(Movable):
    var x: Int

    def __del__(var self):
        pass

def main():
    print(1)
