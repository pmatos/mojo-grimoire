def main():
    var c = True
    var y = Int8(1) if c else 2
    print(y + 127)
    var z = 2 if not c else Int8(1)
    print(z + 127)
