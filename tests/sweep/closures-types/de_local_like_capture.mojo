def main():
    var x = 3
    def f() {imm x}:
        var x = 4
        print(x)
    f()
