def main() raises:
    print(Int(String(7)), String(-4).__int__(), Int(String(1) + String(2)))
    var s = String(9223372036854775807) + String(0)
    try:
        print(s.__int__())
    except err:
        print(err)
    try:
        print(Int(String(False)))
    except err:
        print(err)
    finally:
        print(s)
