@fieldwise_init
struct R(TrivialRegisterPassable):
    var y: Nope
    def __deinit__(deinit self):
        pass

def main():
    print(1)
