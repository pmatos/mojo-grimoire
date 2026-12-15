def main():
    try:
        try:
            raise 42
        except e:
            raise e
    except outer:
        print(outer)
